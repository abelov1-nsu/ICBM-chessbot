CXX = g++
CXXFLAGS = -std=c++17 -O2 -Wall -Wextra -Wpedantic
LDFLAGS = -pthread

TARGET = icbm
SOURCE = ICBM.cpp

.PHONY: all clean release debug

all: $(TARGET)

$(TARGET): $(SOURCE)
	$(CXX) $(CXXFLAGS) $(SOURCE) -o $(TARGET) $(LDFLAGS)

release: CXXFLAGS += -DNDEBUG
release: clean all

debug: CXXFLAGS = -std=c++17 -O0 -g3 -Wall -Wextra -Wpedantic
debug: clean all

clean:
	rm -f $(TARGET)
